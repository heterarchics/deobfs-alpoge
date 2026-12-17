module

public import Proofs.witt_vector_frobenius

@[expose] public section

noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
open spectral_character_approximation.witt_vector_p_adic_framework

def witt_ideal_teichmuller_lift : Prop := forall_prime_ne_two_predicate fun X => witt_vector_word_convergence X

def witt_vector_word_cauchy_property : Prop := forall_prime_ne_two_predicate fun X => witt_vector_word_cauchy X

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
