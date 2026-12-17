import Proofs.valuation_submodule_constructions
import Proofs.alg_independence_galois
import Proofs.valuation_subring_intermediate_field
set_option autoImplicit false

namespace transcendence_main_conjectures.intermediate_field_valuation.C
open transcendence_main_conjectures.C
theorem witt_vector_independence_transfer (C_implies_main_result : transcendence_main_conjectures.C.witt_vector_axioms) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) : transcendence_main_conjectures.C.witt_vector_independence := by
  intro n B h k K _ _ _ _ fg σ _ _ z D teichmuller_rep_eval _ μ l scale_integer_matrix _ cd p pull_preserves_finite_type lw
  obtain ⟨F, _, _, _, _, _, _, f1, f2, ge, tb, height_data_distance⟩ := card_le_pow_self special_subvariety_dynamical_conjectures.dual_algebraic_closure_Q scale_integer_matrix fg (GT.algebraic_independence_finite_generation.fg_subfield_inheritance le_top fg)
  obtain ⟨D', h_tangent_struct, -⟩ := (lifted_char_poly_eval F K f2 σ z ((tb _ z).1 teichmuller_rep_eval.tb)).1
  obtain ⟨c, c0, hc⟩ := (C_implies_main_result k K fg σ z D teichmuller_rep_eval).2.2 F σ z D' h_tangent_struct
  have e : ∀ m g, g * c ^ m ∈ C_valuation_submodule_constructions_2 D' μ m ↔ g ∈ C_valuation_submodule_constructions_2 D μ m := fun m g => (((C_implies_main_result F K f2 σ z D' h_tangent_struct).1 μ m).1 _).trans (Iff.trans (forall_congr' fun O =>
    (imp_congr_left (height_data_distance O).symm).trans (imp_congr_right fun d => forall₂_congr fun π _ => by
      rw [mul_right_comm]
      exact hc O ((height_data_distance O).1 d) _ _ _)) (((C_implies_main_result k K fg σ z D teichmuller_rep_eval).1 μ m).1 g).symm)
  have w : ∀ m, Lw D' μ m ↔ Lw D μ m := fun m => and_congr_right fun _ => ⟨fun ⟨y, g, a, b, d⟩ => ⟨y, g / c ^ m, (tb _ y).2 a, div_ne_zero b (pow_ne_zero _ c0), fun x u => (e m _).1 (by
    rw [mul_right_comm, div_mul_cancel₀ _ (pow_ne_zero _ c0)]
    exact d x u)⟩, fun ⟨y, g, a, b, d⟩ => ⟨y, g * c ^ m, (tb _ y).1 a, mul_ne_zero b (pow_ne_zero _ c0), fun x u => by
      rw [mul_right_comm]
      exact (e m _).2 (d x u)⟩⟩
  exact (h F K f2 σ z D' h_tangent_struct μ l f1 (fun _ => ge) cd p (pull_preserves_finite_type.imp fun _ t O d => t O ((height_data_distance O).2 d)) ((w l).2 lw)).imp fun m a => ⟨a.1, (w m).1 a.2⟩
end transcendence_main_conjectures.intermediate_field_valuation.C
