import Proofs.injective_encoding_instances
import Proofs.primrec_family_enumerable

set_option autoImplicit false
namespace arithmetical_definability.primitive_recursive_family_enumerability
open construction_data_bounded_families_cusp_forms

theorem bprime_vanishes_on_shifted_rep : decidability_closure_properties_godel_encoding_and_encodability := by
  intro Γ ι _ κ _ n
  refine ⟨primrec_family_exists_equiv.2 primrec_family_trivial, fun h => primrec_family_exists_equiv.2 (primrec_family_fin h), fun h => ⟨primrec_family_exists_equiv.2 (primrec_family_exists_equiv.1 h).opt, fun h' => primrec_family_exists_equiv.2 ((primrec_family_exists_equiv.1 h).fin_succ_is_type_fn h'),
    fun h' => ⟨primrec_family_exists_equiv.2 ((primrec_family_exists_equiv.1 h).prod_2 (primrec_family_exists_equiv.1 h')), primrec_family_exists_equiv.2 ((primrec_family_exists_equiv.1 h).G_sum (primrec_family_exists_equiv.1 h'))⟩⟩, fun _ => .rfl,
    fun v => primrec_encode_pair_iff (u := fun a => has_injective_code.cd (v a).1) (v := fun a => has_injective_code.cd (v a).2), fun w i h h' => ?_,
    fun v h => ⟨discr_abs_ge_one Primrec.succ h, (discr_abs_ge_one prime_subgroup h :), (discr_abs_ge_one probability_x h :), fun v' h' => ?_, fun A h' => poly_g_nonvanishing primrec_list_int_get h' h⟩, _, Primrec.const 0, fun _ => rfl⟩
  · obtain ⟨g, p, q⟩ := poly_g_nonvanishing (primrec_list_get 0) h h'
    exact ⟨g, p, fun a => (encode_ofFn_getD (has_injective_code.cd ∘ w a) (i a)).trans (q a)⟩
  · obtain ⟨g, p, q⟩ := h
    obtain ⟨g', p', q'⟩ := h'
    exact ⟨_, Primrec.eq.comp p p', fun a => by rw [← q, ← q']; exact has_injective_code.inj.eq_iff.symm⟩

end arithmetical_definability.primitive_recursive_family_enumerability
