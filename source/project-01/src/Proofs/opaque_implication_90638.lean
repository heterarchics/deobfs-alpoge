import Proofs.diophantine_implication_chains
import Proofs.graded_ideal_specialization

set_option autoImplicit false
theorem ideal_saturation_main_theorems.D.opaque_implication : ideal_saturation_main_theorems.D.base_hypotheses_bundle → ideal_saturation_main_theorems.D.homogeneous_span_and_approximation := fun _ N m _ _ O I => ideal_saturation_main_theorems.D.index_type_main.unit_selector_matrix O (derivation_frame_existence.bounded_multi_indices N m) (fun _ h α a =>
  Finset.mem_finsuppAntidiag.2 ⟨(Finsupp.degree_eq_sum α).symm.trans (by_contra fun q => MvPolynomial.mem_support_iff.1 a (h.coeff_eq_zero q)), Finset.subset_univ _⟩) I
