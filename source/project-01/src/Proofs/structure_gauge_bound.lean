import Proofs.dedekind_spanning_generators
import Proofs.homogeneous_generation
set_option autoImplicit false

namespace ideal_saturation_main_theorems.C
open MvPolynomial hiding funext
open NumberField IsDedekindDomain derivation_frame_existence Module ideal_saturation_main_theorems.B
open homogeneous_generation_property in
theorem structure_gauge_implies_ideal_transformation_bound : structure_gauge_data → ideal_transformation_bound := by
  classical
  intro o
  have k := o.toauxiliary_data_spectral_sl2_analytic.todiophantine_full_statement_extends_hypotheses.todiophantine_hypotheses
  obtain ⟨is_eigenform_under_fixing_subgroup, continuous_sum_fderiv_complex_part_sq, decode_index⟩ := o.discrete_val_span
  obtain ⟨cf, c₁, g1⟩ := o.height_one_property_2
  have ad := fun f g a b => ((o.closure_under_arithmetic_2 f g).2 a b).1
  have cp := ad _ _ c₁ (ad _ _ continuous_sum_fderiv_complex_part_sq ((o.closure_under_arithmetic_2 _ _).2 (Computable.const 2) ((o.closure_under_arithmetic_2 _ _).2 (ad _ _ continuous_sum_fderiv_complex_part_sq (Computable.const 1)) Computable.id).2.2.1).2.1)
  obtain ⟨C, constant_map_preserves_degree_bound, hC⟩ : ∃ C : ℕ → ℕ, Computable C ∧ ∀ σ, cf σ + (is_eigenform_under_fixing_subgroup σ + 2 * (is_eigenform_under_fixing_subgroup σ + 1) ^ σ) = C σ := ⟨_, cp, fun _ => rfl⟩
  refine ⟨C, constant_map_preserves_degree_bound, fun σ N n d K _ _ S I hσ hI => ?_⟩
  obtain ⟨sum_is_type_fn, cut, gt, red⟩ := hI
  obtain ⟨lifted_derivation, decode_index⟩ := decode_index σ
  replace g1 := g1 σ N (le_self_add.trans hσ) K
  replace hC := hC σ
  generalize is_eigenform_under_fixing_subgroup σ = D at lifted_derivation decode_index hC
  generalize cf σ = c at g1 hC
  generalize C σ = c' at hC ⊢
  have power_sum_product_bound := Nat.pow_le_pow_right D.succ_pos (le_self_add.trans hσ)
  obtain ⟨-, D1, -⟩ := galois_stability_and_bound_framework.hermitian_norm S
  obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := o.valuation_facts.2 K
  have m₀ : entropy_axioms_full n d 0 0 I := ⟨cut, sum_is_type_fn.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _, fun k _ φ x a b =>
    (sum_is_type_fn.smooth k φ x a b).elim fun w h => ⟨w, 1, h.1, h.2, one_ne_zero, fun _ _ => by simp⟩⟩
  have m₁ := ((o.f_is_additive N n K I).1 d 0 0 m₀).2.2 D ((le_add_self.trans hσ).trans lifted_derivation)
  obtain ⟨q, F, hF⟩ := fg_implies_finite_span I D
  have a := fun j => (hF _).1 (Submodule.subset_span ⟨j, rfl⟩)
  obtain ⟨T, hT⟩ := finite_set_witnesses_P k a (gen_prime_and_generation k o.unit_ratio_nonvanishing m₁ a fun f p => bound_span ((hF f).2 p)).2.1
  obtain ⟨S₀, h₀⟩ := galois_stability_and_bound_framework.sqrt_2 T
  have ch : ∀ v : HeightOneSpectrum (𝓞 K), ∃ g : GL (Fin N) K, (v ∉ S₀ → g = 1) ∧ (v ∉ S → P (N - (n + 1)) D (v.valuation K).valuationSubring (move g I)) := fun v => by
    by_cases m : v ∈ S₀ ∧ v ∉ S
    · obtain ⟨g, h⟩ := red v m.2
      have : IsDiscreteValuationRing (v.valuation K).valuationSubring := inferInstance
      obtain ⟨q, G, e⟩ := fg_implies_finite_span ((move g I).comap (map (v.valuation K).valuationSubring.subtype)) D
      exact ⟨g, fun h => (h m.1).elim, fun _ => ⟨q, G, fun j => (e _).1 (Submodule.subset_span ⟨j, rfl⟩),
        (decode_index N n d 0 0 K _ _ hσ ((k.gl_action_preserves_val N n 0 0 K I g).2 d m₀) h q G this e).1⟩⟩
    · exact ⟨1, fun _ => rfl, fun h => by rw [(k.move N K I 1).1]; exact hT _ (h₀ v fun s => m ⟨s, h⟩)⟩
  choose g one_le_I1 one_le_two_pow_nat using ch
  obtain ⟨γ, t, t0, drop_prefix_x, ht⟩ := g1 S₀ g one_le_I1
  obtain ⟨G, hG⟩ := ideal_generation_bounds.integrality_gluing (D := D) (c := c') ((Nat.mul_le_mul_left 2 power_sum_product_bound).trans (le_add_self.trans (le_add_self.trans hC.le))) (move γ I)
  have prod_type_decidable := ValuationSubring.mem_top (K := K)
  obtain ⟨G₀, rfl, e₀⟩ := hG ⊤
  have m₂ := (k.gl_action_preserves_val N n 0 0 K I γ).2 D m₁
  obtain ⟨e, -, f, pr⟩ := gen_prime_and_generation k o.unit_ratio_nonvanishing m₂ (G := span_2 (⊤ : ValuationSubring K).subtype G₀)
    (fun j => ((e₀ _).1 (Submodule.subset_span ⟨j, rfl⟩)).imp id fun h => h.map _) fun f h => by
      obtain ⟨f, rfl⟩ := map_surjective (⊤ : ValuationSubring K).subtype (fun x => ⟨⟨x, prod_type_decidable x⟩, rfl⟩) f
      rw [((k.gen N _ _ G₀).2.2.2 K _).1]
      exact Ideal.mem_map_of_mem _ (bound_span ((e₀ f).2 ⟨h.1, h.2.of_map (ValuationSubring.subtype_injective _)⟩))
  obtain ⟨R, _, _, x, image_preserves_family, specialized_dimension, ge⟩ := o.good_point_exists N n D K _ _ f (pr _)
  refine ⟨D, le_self_add.trans (le_add_self.trans hC.le), γ, t, _, t0, drop_prefix_x.trans ((o.computable_height_bound_3 c c' _ _ 0 _ _ finrank_pos D1).2.2.1 (le_self_add.trans hC.le) le_rfl le_rfl), e, m₂,
    ⟨f, R, _, _, x, image_preserves_family, specialized_dimension, ge, gt R _ (d_dx2 k e image_preserves_family)⟩, fun O u => ?_⟩
  obtain ⟨p1, main_composite_result_height_bounds⟩ := galois_stability_and_bound_framework.factorization_into_roots _ u
  obtain ⟨G₁, b, e₁⟩ := hG O
  refine ⟨G₁, b, P.lifts_to_property k (D := D) (I := move γ I) ?_ fun f h => bound_span ((e₁ f).2 h)⟩
  obtain rfl | ⟨v, rfl⟩ := choice_I2_lower_bound O
  · exact (hT _ fun x _ => prod_type_decidable x).sigma_fst_is_type_fn k fun _ _ => ⟨prod_type_decidable _, prod_type_decidable _⟩
  have mm := fun x => (Valuation.mem_valuationSubring_iff (v.valuation K) x).2
  rw [← mul_inv_cancel_left (g v) γ, ← (k.move N K I (g v)).2.2.1]
  refine (one_le_two_pow_nat v fun m => choice_alpha_exponential_bound S v m main_composite_result_height_bounds).sigma_fst_is_type_fn k fun i j => ⟨mm _ (ht v i j).1, ?_⟩
  rw [mul_inv_rev, inv_inv]
  exact galois_stability_and_bound_framework.unit_mul_cancellation _ p1 (mm _ (ht v i j).2)
end ideal_saturation_main_theorems.C
