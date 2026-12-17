import Mathlib
import Proofs.hecke_character_lseries
import Proofs.dedekind_functional_equation
import Proofs.hecke_functional_eq
import Proofs.hecke_l_growth
import Proofs.hecke_artin_equivalence

namespace invariant_function_structure

theorem opaque_main_result_langlands_hecke_rh (h₁ : dirichlet_generalized_rh) (h₂ : dedekind_zeta_rh) : lie_submodule_congruence_data :=
  ⟨h₁, h₂, dedekind_functional_equation_from_hecke, hecke_functional_equation_main_result, hecke_L_function_growth_bound, artin_from_hecke_proposition⟩

end invariant_function_structure
