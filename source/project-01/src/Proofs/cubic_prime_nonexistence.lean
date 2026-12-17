import Proofs.prime_pullback_transcendence
import Proofs.prime_factorization_ideal_cancel
set_option autoImplicit false

theorem height_chain_conjectures.approximation_germ_main.opaque_instance_resolution : height_chain_conjectures.approximation_germ_main.no_cubic_prime_pullback := fun _ _ _ _ f d q c a b e => height_chain_conjectures.frobenius_lift_framework.no_common_zero_degree_ge_two_holds f q d a b ⟨c, e⟩
