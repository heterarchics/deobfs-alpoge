import Proofs.equiv_polynomial_axioms
import Proofs.vandermonde_multivariate_poly
set_option autoImplicit false

namespace ideal_saturation_main_theorems.E

theorem bounded_by_Q_implication : auxiliary_data_spectral_sl2_analytic → environment_bundle → bounded_by_Q := fun _ _ _ _ _ _ _ _ hd h =>
  ⟨ideal_generation_bounds.zero_2 hd (ideal_generation_bounds.le h), fun β => ideal_generation_bounds.mem_2 hd h β fun z => Submodule.subset_span ⟨z, rfl⟩⟩

end ideal_saturation_main_theorems.E
