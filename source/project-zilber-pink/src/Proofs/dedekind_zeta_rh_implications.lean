import Mathlib
import Proofs.langlands_rh_transcendence
import Proofs.dedekind_zeta_rh_implication

namespace invariant_function_structure

theorem opaque_implication_dedekind_zeta_analytic (h : dedekind_zeta_rh) : dirichlet_generalized_rh :=
  extended_scheme_height_properties.opaque_implication_dedekind_zeta_analytic h

theorem dedekind_zeta_rh_implies_langlands_bundle (h : dedekind_zeta_rh) : lie_submodule_congruence_data :=
  opaque_main_result_langlands_hecke_rh (opaque_implication_dedekind_zeta_analytic h) h

end invariant_function_structure
