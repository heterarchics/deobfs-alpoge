module
public import Proofs.dual_height_implication
public import Proofs.height_one_valuation_bound
public import Proofs.transcendence_basis_height_bound
public import Proofs.smooth_frame_approximation
public import Proofs.integral_closure_forms

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual
open scoped NNReal ENNReal
open NumberField IsDedekindDomain smooth_frame_approximation_height_bounds valuation_height_one_bounds Module
open scoped nonZeroDivisors

public theorem main_theorem_assembly_valuation_independence_main_theorems : single_implication_a_to_f := by
  rintro K₀ g L K _ _ _ _ m _ H map_4 ⟨c₀, hc₀, ne⟩ sub ⟨I, I₀, rfl, le⟩
  let 𝔟 : Submodule (𝓞 L) L :=
    { carrier := integral_form_conductor_set L (𝓞 L) (m.canonical_kahler_generator L K)
      zero_mem' := fun O _ _ => by rw [map_zero, zero_smul]; exact integrality_norm_valuation_bounds.zero_form_is_integral _
      add_mem' := fun ha hb O h k => by rw [map_add, add_smul]; exact integrality_norm_valuation_bounds.integral_closed_under_addition (ha O h k) (hb O h k)
      smul_mem' := fun r c hc O h k => by
        rw [Algebra.smul_def, map_mul, mul_smul]
        exact integrality_norm_valuation_bounds.integral_closure_smul_mul (fun _ hx _ hy => O.mul_mem hx hy) (k r) (hc O h k) }
  let J : FractionalIdeal (𝓞 L)⁰ L := ⟨𝔟, FractionalIdeal.isFractional_of_le sub⟩
  have J₀ : J ≠ 0 := fun q => ne (FractionalIdeal.eq_zero_iff.1 q c₀ hc₀)
  have basis := ((K₀.dual_module_height_product_formula_statement L K g).1 m).1
  obtain ⟨L₁, _, _, a, h⟩ := K₀.dual_height_lower_bound_dual_height_bound_instances g L K m I 1 I₀ one_pos map_4 ⟨L, _, ‹_›, RingHom.id L, by
    intro L' K' _ _ _ _ _ b hb j hj w' c hc
    obtain rfl : j = b := RingHom.ext fun x => (algebraMap L' K').injective (RingHom.congr_fun (hj.trans hb.1) x)
    let _ := j.toAlgebra
    obtain ⟨a'⟩ : Nonempty (L' →+* dual_algebraic_closure_Q) := ⟨(IsAlgClosed.lift : L' →ₐ[ℚ] dual_algebraic_closure_Q)⟩
    obtain ⟨s, hs'⟩ := (K₀.dual_number_field_splitting_statement L' a').1 w'
    obtain ⟨w, hs⟩ := (K₀.dual_number_field_splitting_statement L (a'.comp j)).2.1 s
    obtain ⟨O, sum_is_type_fn, a_anticommutes_with_b, valuation_comap_exists_bound⟩ := differential_form_valuation_count_base_case L K g _ J J₀ rfl w
    obtain ⟨T, hT⟩ := transcendence_basis_valuation_bound_valuation_height_one_bounds_2 L K g w O _ m.isTranscendenceBasis sum_is_type_fn a_anticommutes_with_b
    obtain ⟨O', hT', up⟩ := main_result_instance_smooth_frame_approximation_height_bounds L K g w O T hT L' K' w' hb (dual_valuation_height_one_kaehler.compatible_height_one_primes_in_number_field_extension rfl hs hs')
    obtain ⟨f, hf⟩ := dual_valuation_height_one_kaehler.exists_finitely_supported_action K₀.dual_frame_determinant_characterization_dual_height_bound_instances hT (m.coeff : K) fun i => m.coord i
    have f₀ : f ≠ 0 := fun q => m.coeff_ne_zero (Subtype.ext (dual_valuation_height_one_kaehler.injectivity_of_on_algebraically_independent_tuple K₀.dual_frame_determinant_characterization_dual_height_bound_instances basis.1
      (hf.trans (by simp [q, eval_2]))))
    obtain ⟨e, e₀, h₁, h₂⟩ := valuation_subring_fractional_approximation_valuation_height_one_bounds_2 L K w O sum_is_type_fn a_anticommutes_with_b f f₀
    have ord := valuation_comap_exists_bound e⁻¹ (inv_ne_zero e₀) ⟨1, fun _ => f / algebraMap L K e, fun _ => T, fun _ => ⟨h₁, hT.mem⟩, by
      rw [show m.canonical_kahler_generator L K = _ from hf, Fin.sum_univ_one, eval_2, smul_smul, map_inv₀, inv_mul_eq_div]⟩
    obtain ⟨d, hd, d₀, six_element_vector_list⟩ := dual_transcendence_basis_discriminant.height_one_spectrum_ideal_element_bound w J₀
    have int : algebraMap L K (d * e)⁻¹ ∈ O := (a_anticommutes_with_b _).2 ((valuation_le_one_iff_weight_nonneg w (inv_ne_zero (mul_ne_zero d₀ e₀))).2
      (by rw [weight_inv] at ord ⊢; rw [normalized_valuation_mul w d₀ e₀]; omega))
    have reg : algebraMap L' K' c * algebraMap K K' f ∈ O' := dual_valuation_height_one_kaehler.membership_in_subalgebra_via K₀.dual_frame_determinant_characterization_dual_height_bound_instances hT' (by
      have := hc O' hT'.smooth fun r => (hT'.above _).2 (w'.valuation_le_one r)
      rwa [show m.canonical_kahler_generator L' K' = _ from dual_valuation_height_one_kaehler.alg_hom_congruence K₀.dual_wronskian_transfer_dual_height_bound_instances j (algebraMap K K') hj.symm hf, eval_2,
        smul_smul] at this)
    refine ⟨d, sub hd, ?_⟩
    rw [pow_one, ← div_le_one₀ (zero_lt_iff.2 (by simpa using d₀)), ← map_div₀, ← hT'.above]
    convert O'.mul_mem reg (up _ (O.mul_mem int h₂)) using 1
    have q : f * (algebraMap L K (d * e)⁻¹ * (algebraMap L K e / f)) = (algebraMap L K d)⁻¹ := by
      have : algebraMap L K e ≠ 0 := by simpa using e₀
      rw [map_inv₀, map_mul]
      field_simp
    rw [mul_assoc, ← map_mul, q, map_div₀, show algebraMap L' K' (j d) = _ from RingHom.congr_fun hj d, div_eq_mul_inv,
      RingHom.comp_apply, map_inv₀]⟩
  refine ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => (h L' K' b hb).imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans ?_⟩⟩
  rwa [Nat.cast_one, div_one, neg_div, add_div]

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
