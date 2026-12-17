import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.galois_artin_from_hecke
import Proofs.ideal_frobenius_product
import Proofs.conductor_degree_bound
import Proofs.dedekind_zeta_class_bound

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

theorem hecke_implies_artin_reciprocity (hH : Hecke_functional_equation_and_growth) : Artin_from_Hecke :=
  galois_injective_implies_property fun K M _ _ _ _ _ _ ψ hψ =>
    injective_character_property hH conductor_degree_bound_base_case (class_count_degree_bound_from_hecke hH) K M ψ hψ

end artin_l_frobenius

end invariant_function_structure
