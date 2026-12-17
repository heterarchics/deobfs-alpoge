module
public import Proofs.dual_height_implication
public import Proofs.proper_approximation_property
public import Proofs.derivation_valuation_ring

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual
open scoped NNReal ENNReal
open NumberField smooth_frame_approximation_height_bounds

private theorem order_preservation_under_algebra_map (h : dual_wronskian_transfer_dual_space_heights_3) {L K F : Type} [Field L] [CharZero L] [Field K] [Algebra L K] [Field F]
    [Algebra dual_algebraic_closure_Q F] {a : L →+* dual_algebraic_closure_Q} {ψ : K →+* F} (hψ : proper_flat_pullback_cover_structure a ψ) {g : ℕ} {φ : K} {x : Fin g → K} {O : Set K}
    {O' : Set F} (le : ∀ y ∈ O, ψ y ∈ O') (r : differential_form_generated_by L O (eval_2 L φ x)) :
    differential_form_generated_by dual_algebraic_closure_Q O' (eval_2 dual_algebraic_closure_Q (ψ φ) (ψ ∘ x)) := by
  obtain ⟨n, b, f, hb, e⟩ := r
  refine ⟨n, ψ ∘ b, fun j => ψ ∘ f j, fun j => ⟨le _ (hb j).1, fun i => le _ ((hb j).2 i)⟩, ?_⟩
  have := (h L K dual_algebraic_closure_Q F a ψ g (n + 1) (Fin.cons (-φ) b) (Fin.cons x f) hψ.1).1 (by
    simpa [Fin.sum_univ_succ, eval_2, neg_add_eq_zero] using e)
  simpa [Fin.sum_univ_succ, eval_2, neg_add_eq_zero] using this

public theorem prop_hyp_a_multi_hyp_conclusion_public : correlation_vanishing_implies_dim_wise_ideal_bound := by
  intro K₀ hP hQ hG hN hM K _ A m hm
  obtain ⟨F, _, _, ψ, G, hψ, block_to_move_alt, inv, comp⟩ := hG K A m hm
  refine ⟨F, _, _, ψ, hψ, block_to_move_alt, fun 𝒩 h c hc s => ?_⟩
  obtain ⟨w, hw⟩ := (K₀.dual_number_field_splitting_statement K (algebraMap K dual_algebraic_closure_Q)).2.1 s
  have n_complement : ∀ d : K, ψ (algebraMap K _ d) = algebraMap dual_algebraic_closure_Q F (algebraMap K dual_algebraic_closure_Q d) := RingHom.congr_fun hψ.1
  have key : ∀ (v : Valuation F ℝ≥0) t z, dual_form_representable s v (eval_2 dual_algebraic_closure_Q (ψ m.coeff) fun j => ψ (m.coord j)) t →
      (∀ y ∈ 𝒩.germ_image_set z, v (ψ y) ≤ 1) → s.v (algebraMap K dual_algebraic_closure_Q c) * t ≤ 1 := by
    rintro v _ z ⟨boolean_component_weight, T, χ, hT, e, rfl⟩ le
    refine (hN F s _ (ψ (algebraMap K _ c * m.coeff)) (ψ ∘ fun j => m.coord j)).1 v _
      ⟨boolean_component_weight, T, ψ (algebraMap K _ c) * χ, hT, ?_, by rw [map_mul, n_complement, boolean_component_weight.const]⟩
      (order_preservation_under_algebra_map K₀.dual_wronskian_transfer_dual_height_bound_instances hψ le (by simpa [eval_2, transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, mul_smul] using hc z))
    simp only [eval_2, map_mul, mul_smul, Function.comp] at e ⊢
    rw [e]
  obtain h | h := h
  · obtain ⟨z, O, k, φ, k₀, hz, hO, index_map_fin2_to_fin7, mul, fix⟩ := hP K A 𝒩 w s.p s.prime.pos h
    obtain ⟨T, hT⟩ := valuation_height_one_bounds.transcendence_basis_valuation_bound_valuation_height_one_bounds_2 K _ _ w O _ m.isTranscendenceBasis hO index_map_fin2_to_fin7
    obtain ⟨ν, v, j, hν, j₀, affine_transform, boolean_component_weight, fr, cut⟩ := hQ K _ F _ ψ hψ _ s w O T φ hw hT
      (((K₀.dual_frame_determinant_characterization_dual_height_bound_instances K _ _ _).2.2 ((K₀.dual_module_height_product_formula_statement K _ _).1 m).1).2.1 T hT.indep) fix
    obtain ⟨χ, e, -⟩ := ((K₀.dual_frame_determinant_characterization_dual_height_bound_instances dual_algebraic_closure_Q F _ _).2.2 fr.basis).1 (eval_2 dual_algebraic_closure_Q (ψ m.coeff) fun j => ψ (m.coord j))
    have power_2 : ∀ i : ℕ, G.pt (ν ^ i) = s.p ^ (k * i) • G.pt (AlgHom.id dual_algebraic_closure_Q F) := fun i => by
      induction i with
      | zero => exact (one_smul ℕ _).symm
      | succ i ih =>
        rw [pow_succ, show ν ^ i * ν = (ν ^ i).comp ν from rfl, ← G.map_pt, comp _ φ ν mul hν, map_nsmul, G.map_pt,
          AlgHom.comp_id, ih, smul_smul, ← pow_add, mul_add, mul_one, add_comm]
    obtain ⟨n, n₀, hn⟩ := (hN F s _ _ _).2 block_to_move_alt
    have fin : dual_supremum_level s (ψ m.coeff) (fun j => ψ (m.coord j)) < ⊤ := lt_top_iff_ne_top.2 fun q => by
      simpa [q, n₀.ne'] using hn s
    refine (mul_le_mul_right (hM F G s _ _ _ _ _ v _ inv fin (Nat.mul_pos k₀ j₀) (power_2 j) affine_transform ⟨boolean_component_weight, _, χ, fr, e, rfl⟩) _).trans ?_
    exact_mod_cast key v _ z ⟨boolean_component_weight, _, χ, fr, e, rfl⟩ fun y hy => (cut y).1 (by rwa [hz] at hy)
  · simp only [dual_supremum_level, ENNReal.mul_iSup]
    refine iSup₂_le fun v t => iSup_le fun ht => ?_
    have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
    obtain ⟨z, hz⟩ := proper_approximation_property_smooth_frame_approximation_height_bounds_2 K (𝓞 K) ⊥ A 𝒩 h (v.comap ψ).valuationSubring fun r => by
      rw [Valuation.mem_valuationSubring_iff, Valuation.comap_apply, n_complement, ht.1.const, hw]
      exact w.valuation_le_one r
    exact_mod_cast key v t z ht fun y hy => hz hy

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
