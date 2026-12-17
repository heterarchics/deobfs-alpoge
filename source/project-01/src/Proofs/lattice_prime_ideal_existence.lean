import Proofs.ideal_saturation_main_2
import Proofs.taylor_expansion_mod_ideal

set_option autoImplicit false
namespace ideal_saturation_main_theorems

theorem lattice_implies_prime_ideal_existence : combinatorial_structure_probabilistic_independence_bounds_2 → prime_ideal_existence_ideal_saturation_main_theorems := fun h N c k _ G κ x h0 d =>
  formal_implicit_function.height_one_ideal G κ x h0 (fun z => d (((MvPolynomial.eval x).map_det _).trans z)) (h N c k G κ x h0 d).1 ((h N c k G κ x h0 d).2 _)

end ideal_saturation_main_theorems
