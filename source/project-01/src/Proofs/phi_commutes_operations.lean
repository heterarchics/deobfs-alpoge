import Proofs.equiv_polynomial_axioms
import Proofs.ring_hom_evaluation_commute
set_option autoImplicit false

namespace ideal_saturation_main_theorems.E
open derivation_frame_existence derivation_frame_existence.primcodable_structure derivation_frame_existence.primcodable_structure.ring_hom_commutes
namespace subharmonic_constancy
variable {K L : Type} [Field K] [Field L] (φ : K →+* L) {p q m : ℕ}

theorem nz {α : Type} (t : α → K) : (fun a => φ (t a)) = 0 ↔ t = 0 :=
  ⟨fun h => _root_.funext fun a => (map_eq_zero φ).1 (congrFun h a),
    fun h => _root_.funext fun a => (congrArg φ (congrFun h a)).trans (map_zero φ)⟩

theorem term_inv (x : K) : inv_or_one (φ x) = φ (inv_or_one x) := by
  unfold inv_or_one
  by_cases h : x = 0
  · rw [if_pos h, if_pos ((map_eq_zero φ).2 h), map_one]
  · rw [if_neg h, if_neg ((map_ne_zero φ).2 h), map_inv₀]

theorem one_le_I1 (t : Fin p → K) (x : K) : cond_one_or_id (fun a => φ (t a)) (φ x) = φ (cond_one_or_id t x) := by
  unfold cond_one_or_id
  by_cases h : t = 0
  · rw [if_pos h, if_pos ((nz φ t).2 h), map_one]
  · rw [if_neg h, if_neg fun u => h ((nz φ t).1 u)]

theorem exp_split_pi_i_16 (τ : Fin p → K) (π : (Fin m → Fin p) → K) (t : Fin q → Fin p → K) (u : Option (Fin p) × (Fin m → Fin q)) :
    inv_or_one (u.1.elim 1 (φ ∘ τ) * rel_prod_x (fun I => φ (π I)) ((fun l a => φ (t l a)) ∘ u.2)) =
      φ (inv_or_one (u.1.elim 1 τ * rel_prod_x π (t ∘ u.2))) := by
  have a : u.1.elim 1 (φ ∘ τ) = φ (u.1.elim 1 τ) := by
    cases u.1 with
    | none => exact (map_one φ).symm
    | some i => rfl
  have b : rel_prod_x (fun I => φ (π I)) ((fun l a => φ (t l a)) ∘ u.2) = φ (rel_prod_x π (t ∘ u.2)) := by
    simp only [rel_prod_x, map_sum, map_mul, map_prod, Function.comp_apply]
  rw [a, b, ← map_mul, term_inv]

theorem e2 (τ : Fin p → K) (π : (Fin m → Fin p) → K) (t : Fin q → Fin p → K) (z : Fin q → K)
    (k : Option (Fin p) × (Fin m → Fin q) ⊕ Fin q ⊕ Fin q) :
    Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) =>
        inv_or_one (u.1.elim 1 (φ ∘ τ) * rel_prod_x (fun I => φ (π I)) ((fun l a => φ (t l a)) ∘ u.2)))
      (fun l : Fin q ⊕ Fin q => cond_one_or_id (fun a => φ (t (l.elim id id) a)) (l.elim (fun l => φ (z l)) fun l => (φ (z l))⁻¹)) k =
    φ (Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => inv_or_one (u.1.elim 1 τ * rel_prod_x π (t ∘ u.2)))
      (fun l : Fin q ⊕ Fin q => cond_one_or_id (t (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) k) := by
  rcases k with u | l | l
  · exact exp_split_pi_i_16 φ τ π t u
  · exact one_le_I1 φ (t l) (z l)
  · exact (congrArg (cond_one_or_id fun a => φ (t l a)) (map_inv₀ φ (z l)).symm).trans (one_le_I1 φ (t l) (z l)⁻¹)

theorem phi_preserves_sum_condition (t v z : Fin q → K) (c : Prop) [Decidable c] :
    (∑ l, φ (t l) * (φ (v l) / φ (z l)) = if c then 1 else 0) ↔ ∑ l, t l * (v l / z l) = if c then 1 else 0 := by
  rw [← φ.injective.eq_iff, map_sum, apply_ite φ, map_one, map_zero]
  simp only [map_mul, map_div₀]

end subharmonic_constancy
open subharmonic_constancy

theorem implication_chain_of_opaque_props : auxiliary_data_spectral_sl2_analytic → environment_bundle → field_embedding_compatibility_main_implication_chain_5 := by
  intro _ _ ι K L _ _ _ φ E b p y τ'
  have n0 : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  refine ⟨fun ⟨k, anticommuting_kernel_product, q, lq, c, lc, m, lm, f, index_map_x, z', v', t', π', h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero, eval_sum_result⟩ => ?_, ?_⟩
  · choose ξ hξ using fun i => surjective_onto_L φ (reduction_coordinate_height_dichotomy i).2
    obtain rfl : φ ∘ ξ = index_map_x := _root_.funext hξ
    choose π hπ using fun I => surjective_onto_L φ (h5 I)
    obtain rfl : (fun I => φ (π I)) = π' := _root_.funext hπ
    choose z hz using fun l => surjective_onto_L φ (h7 l).2.1
    obtain rfl : (fun l => φ (z l)) = z' := _root_.funext hz
    choose t ht using fun h l a => surjective_onto_L φ ((h7 l).2.2.2 h a)
    obtain rfl : (fun h l a => φ (t h l a)) = t' := _root_.funext fun h => _root_.funext fun l => _root_.funext (ht h l)
    choose v ratio_le_sum_cross using fun l i => implies_surjectivity φ (u := z l) (h7 l).2.2.1 i
    obtain rfl : (fun l i => φ (v l i)) = v' := _root_.funext fun l => _root_.funext (ratio_le_sum_cross l)
    obtain rfl : φ ∘ ξ ∘ f = τ' := h3.symm
    exact ⟨ξ ∘ f, rfl, k, anticommuting_kernel_product, q, lq, c, lc, m, lm, f, ξ, z, v, t, π, (fderiv_re_eq_mul_re φ).1 h1, h2, rfl, fun u => h4 ((nz φ π).2 u),
      fun I => (isomorphic_extension_criterion φ).1 (h5 I), fun i => ⟨n0.1 (reduction_coordinate_height_dichotomy i).1, (isomorphic_extension_criterion φ).1 (reduction_coordinate_height_dichotomy i).2⟩,
      fun l => ⟨n0.1 (h7 l).1, (isomorphic_extension_criterion φ).1 (h7 l).2.1, (exists_root_extending_independent_tuple φ).1 (h7 l).2.2.1, fun h a => (isomorphic_extension_criterion φ).1 ((h7 l).2.2.2 h a)⟩,
      fun h a i => (phi_preserves_sum_condition φ (fun l => t h l a) (fun l => v l i) z _).1 (z_sub_x_ne_zero h a i),
      (val_compatibility φ (fun _ => (map_zero φ).symm) (fun j => exp_split_pi_i_16 φ (ξ ∘ f) π (t j)) fun _ _ => (map_zero φ).symm).1 h_sub_ne_zero,
      (val_compatibility φ (fun _ => rfl) (fun j => e2 φ (ξ ∘ f) π (t j) z) fun _ _ => (map_zero φ).symm).1 eval_sum_result⟩
  · rintro ⟨τ, rfl, k, anticommuting_kernel_product, q, lq, c, lc, m, lm, f, ξ, z, v, t, π, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero, eval_sum_result⟩
    exact ⟨k, anticommuting_kernel_product, q, lq, c, lc, m, lm, f, φ ∘ ξ, fun l => φ (z l), fun l i => φ (v l i), fun h l a => φ (t h l a),
      fun I => φ (π I), (fderiv_re_eq_mul_re φ).2 h1, h2, congrArg (φ ∘ ·) h3, fun u => h4 ((nz φ π).1 u), fun I => (isomorphic_extension_criterion φ).2 (h5 I),
      fun i => ⟨n0.2 (reduction_coordinate_height_dichotomy i).1, (isomorphic_extension_criterion φ).2 (reduction_coordinate_height_dichotomy i).2⟩,
      fun l => ⟨n0.2 (h7 l).1, (isomorphic_extension_criterion φ).2 (h7 l).2.1, (exists_root_extending_independent_tuple φ).2 (h7 l).2.2.1, fun h a => (isomorphic_extension_criterion φ).2 ((h7 l).2.2.2 h a)⟩,
      fun h a i => (phi_preserves_sum_condition φ (fun l => t h l a) (fun l => v l i) z _).2 (z_sub_x_ne_zero h a i),
      (val_compatibility φ (fun _ => (map_zero φ).symm) (fun j => exp_split_pi_i_16 φ τ π (t j)) fun _ _ => (map_zero φ).symm).2 h_sub_ne_zero,
      (val_compatibility φ (fun _ => rfl) (fun j => e2 φ τ π (t j) z) fun _ _ => (map_zero φ).symm).2 eval_sum_result⟩

end ideal_saturation_main_theorems.E
