import Proofs.gauge_data_framework
import Proofs.phi_commutes_operations
set_option autoImplicit false

namespace ideal_saturation_main_theorems.C
open derivation_frame_existence derivation_frame_existence.primcodable_structure derivation_frame_existence.primcodable_structure.ring_hom_commutes ideal_saturation_main_theorems.E ideal_saturation_main_theorems.E.subharmonic_constancy
namespace subharmonic_constancy
variable {K L ι : Type} [Field K] [Field L] [Fintype ι] (φ : K →+* L) {p q m c k : ℕ}

theorem phi_preserves_ring_hom_preserves_computable_realization (y : ι → K) (τ : Fin p → K) (π : (Fin m → Fin p) → K) (z : Fin q → K) (Ξ : Fin c → Fin p × Fin q → K) (t : Fin c → Fin p → Fin p → K) :
    is_quasi_polarizable_by k (φ ∘ y) (φ ∘ τ) (fun I => φ (π I)) (fun l => φ (z l)) (fun h u => φ (Ξ h u)) (fun h a b => φ (t h a b)) ↔ is_quasi_polarizable_by k y τ π z Ξ t := by
  have a : ∀ h u, stab_sup_pi (φ ∘ τ) (fun I => φ (π I)) (fun u => φ (Ξ h u)) (fun a b => φ (t h a b)) u = φ (stab_sup_pi τ π (Ξ h) (t h) u) := fun h =>
    Sum.forall.2 ⟨exp_split_pi_i_16 φ τ π (t h), fun u => term_inv φ (Ξ h u)⟩
  have b : ∀ s x : K, cond_one_or_id ![φ s] (φ x) = φ (cond_one_or_id ![s] x) := fun s x => (congrArg (cond_one_or_id · (φ x)) (show ![φ s] = fun a => φ (![s] a) from _root_.funext (Fin.forall_fin_one.2 rfl))).trans (one_le_I1 φ ![s] x)
  exact and_congr (val_compatibility φ (fun _ => (map_zero φ).symm) a fun _ _ => (map_zero φ).symm) (val_compatibility φ (fun _ => rfl)
    (fun h => Sum.forall.2 ⟨a h, Sum.forall.2 ⟨fun u => b _ _, fun u => (congrArg (cond_one_or_id ![φ (Ξ h u)]) (map_inv₀ φ (z u.2)).symm).trans (b _ _)⟩⟩)
    fun h => Sum.forall.2 ⟨fun _ => (map_zero φ).symm, fun u => (map_inv₀ φ _).symm⟩)
theorem hensel_lemma_uniqueness (t : Fin p → K) (Ξ : Fin p × Fin q → K) (v z : Fin q → K) (c : Prop) [Decidable c] :
    (∑ j, φ (t j) * ∑ l, φ (Ξ (j, l)) * (φ (v l) / φ (z l)) = if c then 1 else 0) ↔ ∑ j, t j * ∑ l, Ξ (j, l) * (v l / z l) = if c then 1 else 0 := by
  rw [← φ.injective.eq_iff, apply_ite φ, map_one, map_zero]
  simp only [map_sum, map_mul, map_div₀]

end subharmonic_constancy
open subharmonic_constancy

theorem gauge_data_implies_ring_homomorphism_transfer : structure_gauge_data → ring_homomorphism_transfer_property := by
  intro _ ι K L _ _ _ φ E b p y τ'
  have n0 : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  refine ⟨fun ⟨q, lq, c, lc, m, lm, z', v', h_dense_subspace, t', π', h1, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero⟩ => ?_, ?_⟩
  · choose τ hτ using fun i => surjective_onto_L φ (reduction_coordinate_height_dichotomy i).2
    obtain rfl : φ ∘ τ = τ' := _root_.funext hτ
    choose π hπ using fun I => surjective_onto_L φ (h5 I)
    obtain rfl : (fun I => φ (π I)) = π' := _root_.funext hπ
    choose z hz using fun l => surjective_onto_L φ (h7 l).2.1
    obtain rfl : (fun l => φ (z l)) = z' := _root_.funext hz
    choose t ht using fun h a i => surjective_onto_L φ ((z_sub_x_ne_zero h).2 a i).1
    obtain rfl : (fun h a i => φ (t h a i)) = t' := _root_.funext fun h => _root_.funext fun a => _root_.funext (ht h a)
    choose Ξ h_stabilizer_3 using fun h u => surjective_onto_L φ ((z_sub_x_ne_zero h).1 u)
    obtain rfl : (fun h u => φ (Ξ h u)) = h_dense_subspace := _root_.funext fun h => _root_.funext (h_stabilizer_3 h)
    choose v ratio_le_sum_cross using fun l i => implies_surjectivity φ (u := z l) (h7 l).2.2 i
    obtain rfl : (fun l i => φ (v l i)) = v' := _root_.funext fun l => _root_.funext (ratio_le_sum_cross l)
    exact ⟨τ, rfl, q, lq, c, lc, m, lm, z, v, Ξ, t, π, (fderiv_re_eq_mul_re φ).1 h1, fun u => h4 ((nz φ π).2 u), fun I => (isomorphic_extension_criterion φ).1 (h5 I), fun i => ⟨n0.1 (reduction_coordinate_height_dichotomy i).1, (isomorphic_extension_criterion φ).1 (reduction_coordinate_height_dichotomy i).2⟩,
      fun l => ⟨n0.1 (h7 l).1, (isomorphic_extension_criterion φ).1 (h7 l).2.1, (exists_root_extending_independent_tuple φ).1 (h7 l).2.2⟩, fun h => ⟨fun u => (isomorphic_extension_criterion φ).1 ((z_sub_x_ne_zero h).1 u), fun a i => ⟨(isomorphic_extension_criterion φ).1 ((z_sub_x_ne_zero h).2 a i).1,
        (hensel_lemma_uniqueness φ (fun j => t h j a) (Ξ h) (fun l => v l i) z _).1 ((z_sub_x_ne_zero h).2 a i).2⟩⟩, (phi_preserves_ring_hom_preserves_computable_realization φ y τ π z Ξ t).1 h_sub_ne_zero⟩
  · rintro ⟨τ, rfl, q, lq, c, lc, m, lm, z, v, Ξ, t, π, h1, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero⟩
    exact ⟨q, lq, c, lc, m, lm, fun l => φ (z l), fun l i => φ (v l i), fun h u => φ (Ξ h u), fun h a i => φ (t h a i), fun I => φ (π I), (fderiv_re_eq_mul_re φ).2 h1,
      fun u => h4 ((nz φ π).1 u), fun I => (isomorphic_extension_criterion φ).2 (h5 I), fun i => ⟨n0.2 (reduction_coordinate_height_dichotomy i).1, (isomorphic_extension_criterion φ).2 (reduction_coordinate_height_dichotomy i).2⟩,
      fun l => ⟨n0.2 (h7 l).1, (isomorphic_extension_criterion φ).2 (h7 l).2.1, (exists_root_extending_independent_tuple φ).2 (h7 l).2.2⟩, fun h => ⟨fun u => (isomorphic_extension_criterion φ).2 ((z_sub_x_ne_zero h).1 u), fun a i => ⟨(isomorphic_extension_criterion φ).2 ((z_sub_x_ne_zero h).2 a i).1,
        (hensel_lemma_uniqueness φ (fun j => t h j a) (Ξ h) (fun l => v l i) z _).2 ((z_sub_x_ne_zero h).2 a i).2⟩⟩, (phi_preserves_ring_hom_preserves_computable_realization φ y τ π z Ξ t).2 h_sub_ne_zero⟩

end ideal_saturation_main_theorems.C
