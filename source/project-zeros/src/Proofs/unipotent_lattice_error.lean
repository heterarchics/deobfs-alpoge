module
public import Proofs.matroid_field_bridge

@[expose] public section

noncomputable section
open scoped ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

def upper_unipotent_matrix_field_valuation_galois {O : Type} [CommRing O] (u : O) : Matrix (Fin 2) (Fin 2) O := !![1, -u; 0, 1]

namespace field_bridge_data
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓)

def infimum_def (𝔟 : integral_element_structure M) (s : O) (E : ℝ) : ℝ :=
  ⨅ e : ℕ, (B.T.rel (B.stab_preserved_under (𝔟.support_pair (algebraMap O 𝔽 s, 1)))
    (B.entropy_dual_of (row_vector_from_pair (s, 1) e) (B.stab_preserved_under (𝔟.b e)) ⊔ B.T.power_2 E (B.stab_preserved_under (𝔟.support_pair (algebraMap O 𝔽 s, 1))))).toReal

end field_bridge_data
end additive_combinatorics_sieve.Field
