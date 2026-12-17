module
public import Proofs.additive_combinatorics_sieve_5
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.siegel_lemma_statement
public import Proofs.siegel_lemma_density
public import Proofs.siegel_galois_implication
public import Proofs.sieve_transfer_exponent
public import Proofs.valuation_monotone_parameters
public import Proofs.galois_field_nonempty_cond
public import Proofs.admissible_witness_existence
public import Proofs.galois_field_decomposition_2
public import Proofs.additive_combinatorics_sieve_17
public import Proofs.step_function_partition
public import Proofs.prime_log_weighted_sum
public import Proofs.integral_exponential_decay
public import Proofs.riemann_hypothesis_zeta_nonvanishing

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve

theorem riemann_hypothesis_from_conditions (matrix_reduction : galois_field_diophantine_approximation_property) (hI : hypothesis_structure_additive_combinatorics_sieve) : RiemannHypothesis := by
  have h_extra_38 : main_prop_existence := field_condition_implies_another matrix_reduction
  have h_extra_27 : prime_detection_prop := implies_field_galois_approximation h_extra_38
  have h_sieve_bound_10 : uniform_nonempty_property := h_implies_main_hypothesis (galois_field_property_implies_nonempty_condition h_extra_27)
  have intro_g : galois_field_decomposition_property := field_properties_combine h_extra_27 (galois_number_field_property_transfer h_extra_38) h_extra_38
  refine riemann_hypothesis_from_property fun δ _ hδ => delta_condition_implies_property (by linarith) ?_
  exact galois_is_galois_instance (nonempty_construction_additive_combinatorics_sieve hI) h_sieve_bound_10 intro_g (implies_opaque_prop h_sieve_bound_10) (galois_number_field_property_alt h_sieve_bound_10) δ hδ

theorem riemann_hypothesis_from_hI (hI : hypothesis_structure_additive_combinatorics_sieve) : RiemannHypothesis :=
  riemann_hypothesis_from_conditions siegel_lemma_holds hI

end additive_combinatorics_sieve
