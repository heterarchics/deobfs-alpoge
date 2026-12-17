import Proofs.jacobian_valuation_model
import Proofs.poly_substitution_chain_rule
set_option autoImplicit false

namespace derivation_frame_existence
open MvPolynomial
theorem substitution_operational_identities_property : subst_operational_identities := fun _ A _ F =>
  ⟨index_type_option.one_2 F, fun g h => index_type_option.mul g h F, fun g _ => index_type_option.hom g F, fun a g _ => index_type_option.scale_gl_by_unit g F a, index_type_option.subst_preserves_property F,
    fun _ _ f => ⟨fun g => index_type_option.map_subst_x g F f, fun Y => index_type_option.map_hessian_sum Y F f, fun I => Matrix.ext fun q r => index_type_option.coeff_map_commute F f r.1 r.2 (I q), index_type_option.eval2hom_coeff_map F f, index_type_option.map_preserves_property_substitution_chain_rule F f⟩,
    fun Y I q => index_type_option.co Y F (I q), fun g x j => index_type_option.eval_pderiv_subst g F (RingHom.id A) x j, fun S g => index_type_option.sub_2 g F S,
    fun _ _ _ D => ⟨index_type_option.commutator_N_d F D, fun _ H α o => H fun z => o ((index_type_option.commutator_N_d F D α).trans (by rw [z, map_zero])), fun g => index_type_option.shift_deriv g F D fun p => index_type_option.commutator_N_d p D,
      fun g => (index_type_option.shift_deriv g.val F D (Δ := extend_derivation_to_poly D) fun p => index_type_option.commutator_N_d p D).trans (congrArg _ (by
        rw [H_det_one, index_type_option.ac, Units.mul_inv_cancel_left]
        rfl))⟩⟩
end derivation_frame_existence
