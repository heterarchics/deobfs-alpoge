import Proofs.empty_module_29
import Proofs.primitive_root_unity
import Proofs.quadratic_fourier_lattice
import Proofs.nat_pow_primrec

namespace galois_stabilizer_arithmetic.nat_computable_arithmetic

open Height NumberField Polynomial Module IntermediateField padic_norm_roots_of_unity

theorem computable_pow_bounded_height_framework {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n := nat_pow_primrec_gaussian_theta_transformations.to_comp.comp hf hg

theorem completion_additive {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n := Primrec.nat_add.to_comp.comp hf hg

theorem mu_smul {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n := Primrec.nat_mul.to_comp.comp hf hg

end galois_stabilizer_arithmetic.nat_computable_arithmetic
